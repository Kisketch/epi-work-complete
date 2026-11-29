#!/bin/sh
# R7-T1: runs after the interruption (sequential, 8 processes)
python3 R7_T1_RD2_anneal.py 8 50 100000 0 R7_T1_RD2_spec.jsonl > R7_T1_RD2_spec.out 2>&1
python3 R7_T1_RD2_anneal.py 8 25 100000 100 R7_T1_RD2_records.jsonl > R7_T1_RD2_records.out 2>&1
python3 R7_T1_RD_anneal.py 8 50 300000 50 > R7_T1_RD_anneal_ext.out 2>&1
