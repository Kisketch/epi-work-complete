<!-- LOG-ONLY / NON-CANONICAL / DO NOT CITE -->
# Colab run record: R7-T1 extended counterexample search (outside the R7.4 spec)

- Started 2026-11-28 (local Colab clock 23:25), runtime with 2 CPUs and 12 GB RAM. Google Drive NOT mounted (no account grant), so output lives only in the runtime under /content/r7/ and is lost if the runtime is recycled.
- Script fetched by wget at commit 27bac37a1dfad710901ec518bbce2b581c8aa75c; `sha256sum -c` OK (ea30d07c...91b6); `python3 -I ... --selftest`: exit 0, SELFTEST PASS.
- Command: `cd /content/r7 && python3 -I R7_T1_colab_bigsearch.py --out /content/r7/R7_T1_colab_bigsearch`
- First output line: `resumed=0 to_run=250 nproc=2`. STATUS: RUNNING (no result yet).
- Complete only if the last line of the .out file starts with `COMPLETE 250/250` and has `AB_mismatches=0`.
- A line starting with `COUNTEREXAMPLE ` is only a candidate until it is recomputed locally in exact arithmetic. A run without one is still category 4.

## Update: stopped by the commander, INCOMPLETE (2/250)

- Output before the stop:
  - `restart 1 done (1/250) best=24652016421085500757/35483430152711770850 calls=200000 A-checked=6 bad=0 below_thr=0 886.3s`
  - `restart 0 done (2/250) best=185559471307031604083/267088171096996832014 calls=200000 A-checked=0 bad=0 below_thr=0 894.3s`
- The two best values are about 0.694747 and 0.694750. Both are above 2/3 and above the prover's 41-letter value of about 0.694478. They were copied from the notebook output and have not been recomputed locally.
- At the measured speed, all 250 restarts on 2 processes would take about 30.9 hours. The earlier 11.5-hour estimate was based on the local machine's speed.
- Reason for stopping: the search was meant to look for a counterexample before a proof was attempted, and the proof has since passed its isolated audit (PASSED_L2). The `KeyboardInterrupt` tracebacks in the notebook come from this manual stop.
- There is no `COMPLETE 250/250` line, so this run must not be cited as a completed search. The runtime and its files were not deleted.
