#!/usr/bin/env python3
"""Replay the round-two BMOR4 certificate with Python integer arithmetic.

Default: regenerate the cubic moment seed, check all interval inequalities,
independently sieve selected cells, and audit total counts by a quotient sieve.
--resieve additionally regenerates EVERY cell with the C segmented sieve.
This is an external computation, not a Lean proof. Python -O is prohibited.
"""
import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def json_safe(value):
    # Keep large exact integers safe even for JSON consumers using binary64.
    if isinstance(value, bool):
        return value
    if isinstance(value, int) and abs(value) > (1 << 53) - 1:
        return str(value)
    if isinstance(value, list) or isinstance(value, tuple):
        return [json_safe(v) for v in value]
    if isinstance(value, dict):
        return {str(k): json_safe(v) for k, v in value.items()}
    return value


def compile_program(source, target, cpp=False):
    compiler = "g++" if cpp else "cc"
    args = [compiler, "-O3", "-std=c++17" if cpp else "-std=c11", str(source), "-o", str(target)]
    subprocess.run(args, check=True)


def decode(packed, metadata, output, checker):
    data = packed.read_bytes()
    require(digest(packed) == metadata["packed_sha256"], "packed SHA256 mismatch")
    require(len(data) == 5 * metadata["rows"], "packed length mismatch")
    left = metadata["start"]
    require(left == checker.START, "start mismatch")
    sums = [0, 0]
    maxcount = 0
    sha = hashlib.sha256()
    with output.open("wb") as stream:
        for index in range(metadata["rows"]):
            value = int.from_bytes(data[5 * index:5 * index + 5], "little")
            c1, c3 = value & ((1 << 20) - 1), value >> 20
            right = checker.next_right(left, metadata["end"])
            require(max(c1, c3) <= (right - left) // 4, "impossible cell counts")
            line = f"{c1} {c3}\n".encode("ascii")
            stream.write(line)
            sha.update(line)
            sums[0] += c1
            sums[1] += c3
            maxcount = max(maxcount, c1, c3)
            left = right
    require(left == metadata["end"], "grid endpoint mismatch")
    require(sha.hexdigest() == metadata["canonical_ascii_sha256"], "decoded SHA256 mismatch")
    require(maxcount == metadata["max_prime_count"], "maximum count mismatch")
    require(sums == metadata["prime_counts_increment"], "count total mismatch")
    return sums


def replay(resieve=False, output=None):
    require(not sys.flags.optimize, "Run without -O: the mathematical checkers use assertions.")
    metadata = json.loads((HERE / "BMOR4_Counts_8b_800b.json").read_text())
    checker = module("bmor4_counts", HERE / "check_adaptive_counts.py")
    cubic = module("bmor4_cubic", HERE / "check_cubic.py")
    table = HERE / "moments_cubic_8000000000.tsv"
    with tempfile.TemporaryDirectory(prefix="bmor4_replay_") as temporary:
        work = Path(temporary)
        moments = work / "moments"
        compile_program(HERE / "prime_moments_cubic.cpp", moments, cpp=True)
        fresh = subprocess.run([str(moments), str(metadata["start"])], check=True,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(fresh.stdout == table.read_bytes(), "regenerated cubic moments differ")
        seed = cubic.analyse(table, metadata["start"], variance_upper=True)
        half = metadata["start"] // 2
        seed_psi = tuple(tuple(half + v for v in bounds)
                         for bounds in seed["deviation_integer_enclosures"])
        require(seed_psi == checker.SEEDS["cubic_variance"], "count checker uses a different seed")
        require(digest(table) == metadata["moment_table_sha256"], "moment hash mismatch")

        decoded = work / "counts.tsv"
        sums = decode(HERE / "BMOR4_Counts_8b_800b.bin", metadata, decoded, checker)
        if resieve:
            sieve = work / "sieve"
            compile_program(HERE / "adaptive_counts.c", sieve)
            regenerated = work / "regenerated.tsv"
            with regenerated.open("wb") as stream:
                subprocess.run([str(sieve), str(metadata["start"]), str(metadata["end"])],
                               check=True, stdout=stream)
            require(digest(regenerated) == metadata["canonical_ascii_sha256"],
                    "full segmented regeneration differs")

        result = checker.verify(decoded, metadata["end"], False, None)
        require(result["rows"] == metadata["rows"], "row total mismatch")
        require(result["seed_cases"]["cubic_variance"]["passes"], "target bound failed")
        require(result["prime_counts_increment"] == sums, "replay sum mismatch")

        audit = work / "audit"
        compile_program(HERE / "audit_count_totals.c", audit)
        endpoints = []
        for n in (metadata["start"], metadata["end"]):
            row = list(map(int, subprocess.check_output([str(audit), str(n)]).split()))
            require(len(row) == 3 and row[0] == n, "audit output format")
            endpoints.append(row)
        require([endpoints[1][a + 1] - endpoints[0][a + 1] for a in range(2)] == sums,
                "independent quotient-count audit failed")
        require(endpoints[0][1:] == list(map(int, seed["prime_counts"])), "seed count audit failed")

        report = {
            "status": "PASS: external exact interval replay; not a Lean proof",
            "all_cell_counts_regenerated_in_this_replay": resieve,
            "count_statistics_status": (
                "Every stored cell was regenerated by the segmented C sieve in this replay."
                if resieve else
                "Stored cell counts were read from the certificate; selected cells and both endpoint totals were independently recomputed. Use --resieve for full cell regeneration."
            ),
            "cubic_moments_regenerated_in_this_replay": True,
            "cubic_generator_stderr": fresh.stderr.decode().strip(),
            "seed": seed,
            "independent_endpoint_counts": endpoints,
            "interval_certificate": result,
            "lean_verified": False,
        }
    text = json.dumps(json_safe(report), ensure_ascii=False, indent=2) + "\n"
    if output:
        Path(output).write_text(text)
    print(text, end="")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resieve", action="store_true", help="regenerate all 792 billion integers' cell counts (several minutes)")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    replay(args.resieve, args.report)
