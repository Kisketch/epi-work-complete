<!-- LOG-ONLY / NON-CANONICAL / DO NOT CITE -->
# Colab run record: R7-T1 extended counterexample search (outside the R7.4 spec)

- Started 2026-11-28 (local Colab clock 23:25), runtime with 2 CPUs and 12 GB RAM. Google Drive NOT mounted (no account grant), so output lives only in the runtime under /content/r7/ and is lost if the runtime is recycled.
- Script fetched by wget at commit 27bac37a1dfad710901ec518bbce2b581c8aa75c; `sha256sum -c` OK (ea30d07c...91b6); `python3 -I ... --selftest`: exit 0, SELFTEST PASS.
- Command: `cd /content/r7 && python3 -I R7_T1_colab_bigsearch.py --out /content/r7/R7_T1_colab_bigsearch`
- First output line: `resumed=0 to_run=250 nproc=2`. STATUS: RUNNING (no result yet).
- Complete only if the last line of the .out file starts with `COMPLETE 250/250` and has `AB_mismatches=0`.
- A line starting with `COUNTEREXAMPLE ` is only a candidate until it is recomputed locally in exact arithmetic. A run without one is still category 4.
