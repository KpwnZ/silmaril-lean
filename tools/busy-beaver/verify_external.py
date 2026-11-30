#!/usr/bin/env python3
"""Fetch pinned binary beepers into a temporary directory and check their Lean imports."""

import argparse
from dataclasses import dataclass
from errno import EEXIST, ENOTEMPTY
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen


REPO = Path(__file__).resolve().parents[2]
REVISION = "8f62b15deefa2694b1faf40d1be175dc1830e75e"
ROOT = f"https://raw.githubusercontent.com/Mira-Cult/math/{REVISION}/turing-machines"


@dataclass(frozen=True)
class Packet:
    directory: str
    states: int
    marked_state: int
    merged_state: int
    marked_sha: str
    companion_sha: str
    companion: str = "companion.tm"
    embedded: tuple[str, str] | None = None
    upstream_map: tuple[str, str] | None = None


PACKETS = (
    Packet(
        "np-equals-conp/beeper284", 284, 99, 95,
        "0c924f63d3cdd89f97078aef409010fa868b189466ab186a17e105f81e9279aa",
        "5b2e39f9df0b872c0854273df7f2b7f050fdce525363538dea5c9dfabdcad868",
        embedded=(
            "formalization/Shared/Beeping/NPcoNP/Inputs/selected284-events.tm",
            "formalization/Shared/Beeping/NPcoNP/Inputs/selected285-exit.tm",
        ),
        upstream_map=(
            "formalization/Shared/Beeping/NPcoNP/Inputs/selected284-event-quotient.json",
            "ca6d1ee442d0391b3a8dcd85520d41d706ddfe633fea6bc0e683c93d20f34a95",
        ),
    ),
    Packet(
        "np-equals-conp/beeper266", 266, 104, 100,
        "c5b0a16ce6edba5df3372ab9d6290db8d7ca747a6660a9d10f3a9d1fc8e5331c",
        "668c5c91d2510aadc0fac6342f80fc3f4d248d6a2fd828d375a45b57e780e712",
        companion="machine.tm",
        upstream_map=(
            "reproducibility/source/problems/np-conp-formulations/selector/continuation/"
            "compact/control_regions/machines/reuse_clock_roles_zero_geometry_selected/"
            "event-quotient.json",
            "5ac2bd66291df669620ab3c2bb75bde2546600fa7e843a8c841845cb79ccce31",
        ),
    ),
    Packet(
        "p-equals-np-285", 285, 121, 117,
        "1aeafb43c7a9a8f599476ea23bbb5723506d33ca26e5186771fb942a88ad19d7",
        "12fba54d7e9c51ca6e149ae4103a3753378a7cff7cfb3e66bcda19804bfeb880",
        embedded=(
            "formalization/Shared/PNP/Record285/events.tm",
            "formalization/Shared/PNP/Record285/companion.tm",
        ),
    ),
)


def fetch(packet: Packet, path: str, digest: str) -> bytes:
    url = f"{ROOT}/{packet.directory}/{path}"
    with urlopen(url, timeout=30) as response:
        data = response.read()
    actual = sha256(data).hexdigest()
    if actual != digest:
        raise ValueError(f"{url}: expected SHA-256 {digest}, received {actual}")
    return data


def verify(packet: Packet, directory: Path, output: Path | None) -> None:
    print(f"Checking {packet.directory} at {REVISION}", flush=True)
    marked = fetch(packet, "events.tm", packet.marked_sha)
    companion = fetch(packet, packet.companion, packet.companion_sha)
    if packet.embedded:
        embedded_marked, embedded_companion = packet.embedded
        if fetch(packet, embedded_marked, packet.marked_sha) != marked:
            raise ValueError(f"{packet.directory}: marked embedded literal differs")
        if fetch(packet, embedded_companion, packet.companion_sha) != companion:
            raise ValueError(f"{packet.directory}: companion embedded literal differs")
    if packet.upstream_map:
        path, digest = packet.upstream_map
        published_map = json.loads(fetch(packet, path, digest))["mapping"]
        expected_map = [
            1 if q == packet.merged_state else q - (q > packet.merged_state)
            for q in range(packet.states + 1)
        ]
        if published_map != expected_map:
            raise ValueError(f"{packet.directory}: published quotient map differs")
    marked_path = directory / "events.tm"
    marked_path.write_bytes(marked)
    companion_path = directory / "companion.tm"
    companion_path.write_bytes(companion)
    subprocess.run([
        "lake", "env", "lean", "-E", "warning", "--run", "tools/busy-beaver/VerifyExternal.lean",
        str(marked_path), str(companion_path), str(packet.states),
        str(packet.marked_state), str(packet.merged_state),
    ], cwd=REPO, check=True)
    if output is not None:
        keep_tables(output / packet.directory, (("events.tm", marked), (packet.companion, companion)))


def keep_tables(destination: Path, tables: tuple[tuple[str, bytes], ...]) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".checked-beeper-", dir=destination.parent) as scratch:
        staged = Path(scratch) / "tables"
        staged.mkdir()
        for name, data in tables:
            (staged / name).write_bytes(data)
        try:
            staged.rename(destination)
        except OSError as error:
            if error.errno not in (EEXIST, ENOTEMPTY):
                raise
            if not all((destination / name).is_file() and (destination / name).read_bytes() == data
                       for name, data in tables):
                raise FileExistsError(f"existing table directory differs: {destination}") from error
    print(f"Verified local tables: {destination}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    packets = {Path(packet.directory).name: packet for packet in PACKETS}
    parser.add_argument("--packet", choices=packets, help="check one release (default: all)")
    parser.add_argument("--output-dir", type=Path,
                        help="keep verified tables for local use under this directory")
    args = parser.parse_args()
    selected = (packets[args.packet],) if args.packet else PACKETS
    subprocess.run([
        "lake", "build", "--wfail", "+Silmaril.Computability.BusyBeaver.Cryptids.External.Examples"
    ], cwd=REPO, check=True)
    with TemporaryDirectory(prefix="silmaril-external-beepers-") as directory:
        for packet in selected:
            verify(packet, Path(directory), args.output_dir)


if __name__ == "__main__":
    main()
