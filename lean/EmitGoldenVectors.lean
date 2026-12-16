/-
  CostCert v1.0.0 — Deterministic Golden-Vector Oracle Emitter (`EmitGoldenVectors.lean`)
  Run via:
    lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean
  Emits canonical LF-normalized `artifacts/golden_vectors.json` + `artifacts/golden_vectors.sha256`
  directly from Lean's kernel-checked `checkCert` and `exactComputedBound`.
-/
import CertificateCheckerAndSoundness

open CostCert

/-! ### Minimal Pure-Init FIPS 180-4 SHA-256 Implementation (Zero External Dependencies) -/

private def sha256K : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padSha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    out := out.push ((bitLen >>> shift) &&& 0xFF).toUInt8
  return out

private def readBE32 (b : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (b.get! off).toUInt32
  let b1 := (b.get! (off + 1)).toUInt32
  let b2 := (b.get! (off + 2)).toUInt32
  let b3 := (b.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def hexByte (v : UInt32) : String :=
  let digits := "0123456789abcdef".toList
  let hi := ((v >>> 4) &&& 0xF).toNat
  let lo := (v &&& 0xF).toNat
  String.ofList [digits[hi]!, digits[lo]!]

private def hexU32 (v : UInt32) : String :=
  hexByte (v >>> 24) ++ hexByte (v >>> 16) ++ hexByte (v >>> 8) ++ hexByte v

private def sha256Hex (s : String) : String := Id.run do
  let padded := padSha256 s.toUTF8
  let mut h : Array UInt32 :=
    #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  let blocks := padded.size / 64
  for blk in [0:blocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  let mut out := ""
  for word in h do
    out := out ++ hexU32 word
  return out

/-! ### Canonical Deterministic JSON Serialization -/

private def jsonEscape (s : String) : String :=
  s.foldl (fun acc ch =>
    match ch with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | _ => acc.push ch) ""

private def jsonStr (s : String) : String := "\"" ++ jsonEscape s ++ "\""

private def jsonBool (b : Bool) : String := if b then "true" else "false"

private def jsonIntList (xs : List Int) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def jsonIntMatrix (rows : List (List Int)) : String :=
  "[" ++ String.intercalate ", " (rows.map jsonIntList) ++ "]"

private def jsonChannel (ch : Channel) : String :=
  "{" ++
    "\"src\": " ++ toString ch.src ++ ", " ++
    "\"dst\": " ++ toString ch.dst ++ ", " ++
    "\"capacity\": " ++ toString ch.capacity ++ ", " ++
    "\"send_cost\": " ++ toString ch.sendCost ++
  "}"

private def jsonEffects (e : EffectFlags) : String :=
  "{" ++
    "\"has_heap_alloc\": " ++ jsonBool e.hasHeapAlloc ++ ", " ++
    "\"has_throw\": " ++ jsonBool e.hasThrow ++ ", " ++
    "\"has_indirect_call\": " ++ jsonBool e.hasIndirectCall ++ ", " ++
    "\"has_unbounded_recursion\": " ++ jsonBool e.hasUnboundedRecursion ++
  "}"

private def jsonPolicy (p : EffectPolicy) : String :=
  "{" ++
    "\"require_zero_alloc\": " ++ jsonBool p.requireZeroAlloc ++ ", " ++
    "\"require_no_throw\": " ++ jsonBool p.requireNoThrow ++ ", " ++
    "\"require_no_indirect_call\": " ++ jsonBool p.requireNoIndirectCall ++ ", " ++
    "\"require_no_unbounded_recursion\": " ++ jsonBool p.requireNoUnboundedRecursion ++
  "}"

private def jsonPayload (p : CertPayload) : String :=
  match p with
  | .farkasLinear rows rhs lam obj bound =>
      "{" ++
        "\"kind\": \"farkas_linear\", " ++
        "\"rows\": " ++ jsonIntMatrix rows ++ ", " ++
        "\"rhs\": " ++ jsonIntList rhs ++ ", " ++
        "\"multipliers\": " ++ jsonIntList lam ++ ", " ++
        "\"objective\": " ++ jsonIntList obj ++ ", " ++
        "\"bound\": " ++ toString bound ++
      "}"
  | .overshootAffine i0 n stride stepCost bitwidth isSigned
      earlyBreakPossible breakPotential breakExitCost claimedBound =>
      "{" ++
        "\"kind\": \"overshoot_affine\", " ++
        "\"i0\": " ++ toString i0 ++ ", " ++
        "\"n\": " ++ toString n ++ ", " ++
        "\"stride\": " ++ toString stride ++ ", " ++
        "\"step_cost\": " ++ toString stepCost ++ ", " ++
        "\"bitwidth\": " ++ toString bitwidth ++ ", " ++
        "\"is_signed\": " ++ jsonBool isSigned ++ ", " ++
        "\"early_break_possible\": " ++ jsonBool earlyBreakPossible ++ ", " ++
        "\"break_potential\": " ++ toString breakPotential ++ ", " ++
        "\"break_exit_cost\": " ++ toString breakExitCost ++ ", " ++
        "\"claimed_bound\": " ++ toString claimedBound ++
      "}"
  | .degree2Triangular n stepCost scale claimedBound =>
      "{" ++
        "\"kind\": \"degree2_triangular\", " ++
        "\"n\": " ++ toString n ++ ", " ++
        "\"step_cost\": " ++ toString stepCost ++ ", " ++
        "\"scale\": " ++ toString scale ++ ", " ++
        "\"claimed_bound\": " ++ toString claimedBound ++
      "}"
  | .twoPhase x0 limitN stepCost0 stepCost1 flipCost
      phi0AtFlip phi1AtFlip reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip claimedBound =>
      "{" ++
        "\"kind\": \"two_phase\", " ++
        "\"x0\": " ++ toString x0 ++ ", " ++
        "\"limit_n\": " ++ toString limitN ++ ", " ++
        "\"step_cost0\": " ++ toString stepCost0 ++ ", " ++
        "\"step_cost1\": " ++ toString stepCost1 ++ ", " ++
        "\"flip_cost\": " ++ toString flipCost ++ ", " ++
        "\"phi0_at_flip\": " ++ toString phi0AtFlip ++ ", " ++
        "\"phi1_at_flip\": " ++ toString phi1AtFlip ++ ", " ++
        "\"reverse_flip_allowed\": " ++ jsonBool reverseFlipAllowed ++ ", " ++
        "\"phi1_at_rev_flip\": " ++ toString phi1AtRevFlip ++ ", " ++
        "\"phi0_at_rev_flip\": " ++ toString phi0AtRevFlip ++ ", " ++
        "\"claimed_bound\": " ++ toString claimedBound ++
      "}"
  | .halvingLog v0 divisor stepCost guardMin isSignedShift initialSignedVal claimedBound =>
      "{" ++
        "\"kind\": \"halving_log\", " ++
        "\"v0\": " ++ toString v0 ++ ", " ++
        "\"divisor\": " ++ toString divisor ++ ", " ++
        "\"step_cost\": " ++ toString stepCost ++ ", " ++
        "\"guard_min\": " ++ toString guardMin ++ ", " ++
        "\"is_signed_shift\": " ++ jsonBool isSignedShift ++ ", " ++
        "\"initial_signed_val\": " ++ toString initialSignedVal ++ ", " ++
        "\"claimed_bound\": " ++ toString claimedBound ++
      "}"
  | .coreFiPipeline numNodes nodeWcets channels ranks latencies claimedBound =>
      "{" ++
        "\"kind\": \"corefi_pipeline\", " ++
        "\"num_nodes\": " ++ toString numNodes ++ ", " ++
        "\"node_wcets\": " ++ jsonNatList nodeWcets ++ ", " ++
        "\"channels\": [" ++ String.intercalate ", " (channels.map jsonChannel) ++ "], " ++
        "\"ranks\": " ++ jsonNatList ranks ++ ", " ++
        "\"latencies\": " ++ jsonNatList latencies ++ ", " ++
        "\"claimed_bound\": " ++ toString claimedBound ++
      "}"

private def jsonGoldenVector (gv : GoldenVector) : String :=
  let accepted := checkCert gv.cert
  let computed := exactComputedBound gv.cert.payload
  "    {\n" ++
  "      \"id\": " ++ jsonStr gv.id ++ ",\n" ++
  "      \"category\": " ++ jsonStr gv.category ++ ",\n" ++
  "      \"description\": " ++ jsonStr gv.description ++ ",\n" ++
  "      \"lean_accept\": " ++ jsonBool accepted ++ ",\n" ++
  "      \"lean_computed_bound\": " ++ toString computed ++ ",\n" ++
  "      \"effects\": " ++ jsonEffects gv.cert.effects ++ ",\n" ++
  "      \"policy\": " ++ jsonPolicy gv.cert.policy ++ ",\n" ++
  "      \"payload\": " ++ jsonPayload gv.cert.payload ++ "\n" ++
  "    }"

def renderGoldenVectorsJson : String :=
  "{\n" ++
  "  \"schema\": \"costcert.golden_vectors.v1\",\n" ++
  "  \"lean_version\": \"4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString goldenVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" (goldenVectors.map jsonGoldenVector) ++ "\n" ++
  "  ]\n" ++
  "}\n"

def main : IO Unit := do
  -- Ensure Lean runtime agrees with kernel expectations on every vector
  for gv in goldenVectors do
    let acc := checkCert gv.cert
    let bnd := exactComputedBound gv.cert.payload
    if acc != gv.expectedAccept || bnd != gv.expectedBound then
      throw <| IO.userError s!"Golden vector mismatch on {gv.id}"
  let jsonText := renderGoldenVectorsJson
  let digest := sha256Hex jsonText
  let outDir : System.FilePath :=
    if (← System.FilePath.pathExists "artifacts") then "artifacts" else "../artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.sha256"
  IO.FS.writeFile jsonPath jsonText
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"Emitted {goldenVectors.length} Lean 4.37.0 golden vectors -> {jsonPath}"
  IO.println s!"SHA-256: {digest}"
