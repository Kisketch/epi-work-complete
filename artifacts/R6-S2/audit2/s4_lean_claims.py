# audit2 s4: check Lean-related claims of the paper against files in the repo (no Lean rebuild)
import re,hashlib,subprocess,sys
def rd(p): return open(p,encoding='utf-8').read()
tex=rd('artifacts/R6-S2/paper_draft.tex'); yml=rd('.github/workflows/lean-audit.yml')
E='epi_formal/EpiFormal/'
mods={m:rd(E+m+'.lean') for m in ['R6S7Mstar','R6S2Kl','R6S2Blocks','R6S2Realize','R6S2Localize','R6S2Main','R7T1Gap','R7T1Cstar','R8U5Local','R8U5Lower','R8U4Sqrt3','R8Kappa']}
aud={a:rd('epi_formal/'+a+'.lean') for a in ['AuditR6S2','AuditR6S7','AuditR7T1','AuditR8']}
alltxt='\n'.join(mods.values())+'\n'.join(aud.values())
names=['propA','propA_int','main_strict','main','main_simple','two_thirds_mem_lowerBounds','cstar_gt','cstar_ge','local_cert',
 'U5_irrational','cstarReal_ge','kappaStar_ge','letter_two','R_bound','beta0_notMem','KL_beta0','cfDigits_sqrt3','U4a',
 'cstarReal_sqrt3','cstarReal_sqrt3_attained','kappaStar_eq','kappaStar_attained_sqrt3','pin_U5','pin_U4a','pin_kappa','cfEquiv','cfDigits',
 'prop1','mstar_ge_half','cor2_K_ge_two','cor2_K_eq_one','nu_ge_half','StatementR6S2','StatementS1','S1_all','S1a','S1b','S1c','S1d','lemma0',"cor0'",
 'cstar_ge_quarter_irrational',"cstar_only_W'",'nu_bounds','main_example11','nu_one_one','cstar_example11','sanity_extremal','tendsto_conv','cf_algorithm','nuSimple']
miss=[n for n in names if not re.search(r'(theorem|lemma|def|abbrev)\s+(\w+\.)*'+re.escape(n)+r'(?![\w\'])',alltxt)]
print("declarations named in the paper but not found:",miss)
print("NEG CONTROL bogus name found?",bool(re.search(r'theorem\s+bogus_name_xyz',alltxt)))
# cross check every \texttt{...} token that looks like a Lean name
toks=set(re.findall(r'\\texttt\{([^}]*)\}',tex[tex.index('\\section{Formal verification}'):tex.index('\\section{Scope and limitations}')]))
bad=[]
for t in sorted(toks):
    u=t.replace('\\_','_').replace('\\#','#').replace('\\','')
    last=u.split('.')[-1].split()[0] if u.split() else u
    if not (last in alltxt or u in yml or u in alltxt): bad.append(u)
print("texttt tokens (Sec. Lean) not found literally in Lean sources/yml:",bad)
# gates
def gate(src):
    return sorted(set(re.findall(r"'([A-Za-z0-9_.']+)'|\b((?:R6S7|R6S2|R7T1|R8)\.[A-Za-z0-9_.']+)",src)))
for pat in ['R7T1','R8','R6S2','R6S7']:
    g=sorted(set(re.findall(r'(?<![\w.])('+pat+r'\.[A-Za-z0-9_.]+\'?)',yml)))
    g=[x.rstrip('.') for x in g if not x.endswith(('.lean','.log'))]
    print(pat,"names in yml:",len(g)); 
    if pat in('R7T1',): print("   ",g)
pins=re.findall(r'\bpin_\w+',yml); print("pins in yml:",sorted(set(pins)))
for a,t in aud.items():
    pr=re.findall(r"^#print axioms (\S+)",t,flags=re.M); print(a,"#print axioms lines:",len(pr),"distinct",len(set(pr)))
    missing=[x for x in pr if x not in yml]
    print("    printed but absent from yml:",missing[:10])
# forbidden tokens (outside comments, crude)
def strip(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S); return re.sub(r'--.*','',t)
for m,t in list(mods.items())+list(aud.items()):
    hits=re.findall(r'\b(sorry|admit|native_decide|ofReduceBool|unsafe|implemented_by)\b|^axiom\b',strip(t),flags=re.M)
    if hits: print("FORBIDDEN in",m,hits)
print("forbidden-token scan done; NEG CONTROL:",bool(re.findall(r'\bsorry\b',strip('theorem x : True := by sorry'))))
# decide
for m,t in mods.items():
    s=strip(t); k=len(re.findall(r'decide \+kernel',s)); d=len(re.findall(r'\bdecide\b(?! \+kernel)',s))
    if k or d: print("decide usage",m,"+kernel:",k,"plain:",d)
# imports
for m in ['R6S7Mstar','R7T1Gap','R7T1Cstar','R8U5Local','R8U5Lower','R8U4Sqrt3','R8Kappa']:
    print(m,"imports",re.findall(r'^import (\S+)',mods[m],flags=re.M)[:8])
# byte identity to formal/ and sha recorded in logs
pairs=[('R7T1Gap','R7_T1'),('R7T1Cstar','R7_T1_cstar'),('R8U5Local','R8_U5_local'),('R8U5Lower','R8_U5_lower'),('R8U4Sqrt3','R8_U4_sqrt3'),('R8Kappa','R8_kappa')]
logs=rd('formal/R7_T1.log')+rd('formal/R8.log')
for m,f in pairs:
    a=open(E+m+'.lean','rb').read(); b=open('formal/'+f+'.lean','rb').read(); h=hashlib.sha256(a).hexdigest()
    print(m,"identical to formal copy:",a==b,"sha in log:",h in logs)
for m,f in [('AuditR7T1','R7_T1_audit'),('AuditR8','R8_audit')]:
    a=open('epi_formal/'+m+'.lean','rb').read(); b=open('formal/'+f+'.lean','rb').read(); h=hashlib.sha256(a).hexdigest()
    print(m,"identical:",a==b,"sha in log:",h in logs)
allrec=logs+rd('formal/R6_S2.log')+rd('formal/R6_S7.log')+rd('PLAN_GRAPH.md')
for s in ['46011329540','65db490','46110437346','46d1a36','46243212499','866f9d6','46258792789','0fc25fb','9399','9401','9405','eb6cafb7']:
    print(s,"in tex:",s in tex,"in formal logs/PLAN:",s in allrec)
print("COMPLETED s4_lean_claims")
