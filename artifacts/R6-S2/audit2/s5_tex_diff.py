# audit2 s5: unchanged-text check vs 7b86f4e, symbol usage by section, refs. 
import re,subprocess,difflib,hashlib
new=open('artifacts/R6-S2/paper_draft.tex',encoding='utf-8').read()
old=subprocess.run(['git','cat-file','-p','7b86f4e:artifacts/R6-S2/paper_draft.tex'],capture_output=True,check=True).stdout.decode()
print('new sha256',hashlib.sha256(new.encode()).hexdigest())
def seg(t,a,b): i=t.index(a); return t[i:t.index(b,i)]
blocks=[('Sections 2-7','\\section{Definitions and the finite graph}','% =====================================================================================\n\\section{Proof of Theorem C}','% =====================================================================================\n\\section{Examples and numerics}'),]
a=seg(new,'\\section{Definitions and the finite graph}','\\section{Proof of Theorem C}'); b=seg(old,'\\section{Definitions and the finite graph}','\\section{Examples and numerics}')
print('Sections 2-7 identical to 7b86f4e:',a==b,len(a),len(b))
for lab in ['thm:A','thm:B']:
    f=lambda t: t[t.index('\\begin{introthm}\\label{'+lab+'}'):t.index('\\end{introthm}',t.index('\\label{'+lab+'}'))]
    print('statement',lab,'identical:',f(new)==f(old))
f=lambda t: t[t.index('\\subsection{The case $W=\\varnothing$'):t.index('\\begin{example}[The number $e$')]
print('Subsec W-empty identical:',f(new)==f(old))
f=lambda t: t[t.index('\\begin{example}[Calibration'):t.index('\\end{example}',t.index('\\begin{example}[Calibration'))]
print('Ex calib identical:',f(new)==f(old))
f=lambda t: re.sub(r'\\allowbreak','',t[t.index('\\begin{example}[The number $e$'):t.index('% PLACEHOLDER-BIB: a verified original')])
print('Ex e identical up to \\allowbreak:',f(new)==f(old))
print('NEG CONTROL (altered text detected):',f(new)!=f(old).replace('N=1','N=2'))
# refs/labels
labels=re.findall(r'\\label\{([^}]+)\}',new); refs=set(re.findall(r'\\(?:ref|eqref)\{([^}]+)\}',new)); bibs=re.findall(r'\\bibitem\{([^}]+)\}',new)
cites=set(x.strip() for c in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}',new) for x in c.split(','))
print('dup labels',[l for l in set(labels) if labels.count(l)>1],'undef refs',refs-set(labels),'undef cites',cites-set(bibs),'uncited bib',set(bibs)-cites)
print('references to removed label cor:half:',new.count('cor:half'))
# tags
tags=re.findall(r'\\tag\{([^}]+)\}',new); print('duplicate tags',[t for t in set(tags) if tags.count(t)>1])
used=set(re.findall(r'\((E\d|U\d+|X\d|HC|HD|Sp)\)',new)); print('used tags without definition:',sorted(x for x in used if x not in tags and x!='Sp'))
# symbols per section (non-comment)
body='\n'.join(re.sub(r'(?<!\\)%.*','',l) for l in new.split('\n'))
secs=re.split(r'\\section\{',body)[1:]
syms=['\\chi','\\zeta','\\mu','\\gamma','\\hat\\gamma','\\Phi','\\Gamma','\\varphi','\\psi','\\Psi','\\Delta','\\omega','\\lambda','\\tau','\\sg','\\mathcal N','\\hat\\beta','\\kappa','\\Omega','\\Lambda','h_n','Z_n','U_i','V_i','I_n','\\bar n','\\tilde n']
for s in syms:
    print(s.ljust(14),[ (i+1,len(re.findall(re.escape(s)+r'(?![A-Za-z])',x))) for i,x in enumerate(secs) if re.search(re.escape(s)+r'(?![A-Za-z])',x)])
print('COMPLETED s5_tex_diff')
