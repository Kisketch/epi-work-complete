# audit2 s6: crude stdlib text extraction from the audit PDF (no poppler). Math glyphs/fonts are NOT decoded reliably.
import re,zlib,sys
d=open(sys.argv[1],'rb').read()
out=[]; n=0
lig={0x1b:'ff',0x1c:'fi',0x1d:'fl',0x1e:'ffi',0x1f:'ffl',0x15:'--',0x16:'---',0x10:'"',0x11:'"',0x7f:'-',0x27:"'"}
for m in re.finditer(rb'stream\r?\n',d):
    e=d.find(b'endstream',m.end())
    try: s=zlib.decompress(d[m.end():e])
    except Exception:
        try: s=zlib.decompressobj().decompress(d[m.end():e])
        except Exception: continue
    if b' Tf' not in s or b'TJ' not in s: continue
    n+=1; t=''
    for a in re.finditer(rb'\[((?:\((?:\\.|[^\\)])*\)|[^\]])*)\]TJ|(-?[\d.]+) (-?[\d.]+) Td',s):
        if a.group(1) is None:
            if abs(float(a.group(3)))>6: t+='\n'
            else: t+=' '
            continue
        for p in re.finditer(rb'\(((?:\\.|[^\\)])*)\)|(-?[\d.]+)',a.group(1)):
            if p.group(2): 
                if float(p.group(2))<-200: t+=' '
                continue
            b=p.group(1); b=re.sub(rb'\\([0-7]{1,3})',lambda q:bytes([int(q.group(1),8)&255]),b); b=re.sub(rb'\\(.)',rb'\1',b)
            t+=''.join(lig.get(c,chr(c) if 32<=c<127 else '~') for c in b)
    out.append('=== page-stream %d ===\n'%n+t)
txt='\n'.join(out); open(sys.argv[2],'w').write(txt)
print('page content streams:',n,'chars:',len(txt))
print("'??' occurrences:",txt.count('??'))
for k in ['Theorem A','Theorem C','Theorem D','Corollary 1.1','Remark 10.1','not been audited','no external review, which','References']:
    print(repr(k),txt.count(k))
print('COMPLETED s6_pdftext')
