"""Module entrypoint for `python -m costcert`."""

from __future__ import annotations

from costcert.mcp_adapter import main

if __name__ == "__main__":
    raise SystemExit(main())
