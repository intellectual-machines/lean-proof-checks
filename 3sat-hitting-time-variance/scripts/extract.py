import re,sys
base='/home/claude/math/lean/OAI/Probability/SATVariance/'
def blocks(fn):
    txt=open(base+fn).read()
    a=txt.index('open scoped Classical ENNReal') if 'open scoped Classical ENNReal' in txt else txt.index('namespace RandomKSAT')
    a=txt.index('\n',a)+1
    b=txt.index('end RandomKSAT')
    body=txt[a:b]
    lines=body.split('\n')
    starts=[i for i,l in enumerate(lines) if re.match(r'^(private |protected |noncomputable )*(lemma|theorem|def|instance|abbrev|structure|inductive)\b',l)]
    # extend start backwards for doc comments / attributes
    res=[]
    for k,s in enumerate(starts):
        e=starts[k+1] if k+1<len(starts) else len(lines)
        s0=s
        while s0>0 and (lines[s0-1].startswith('@[') or lines[s0-1].startswith('/--') or lines[s0-1].startswith('  ') and False):
            s0-=1
        m=re.match(r'^(?:private |protected |noncomputable )*(?:lemma|theorem|def|instance|abbrev|structure|inductive)\s+([^\s.:({\[]+)',lines[s])
        name=m.group(1) if m else '?'
        res.append((name,'\n'.join(lines[s0:e]).rstrip()+'\n'))
    return res
def pick(fn,names=None,excl=()):
    out=[]
    bl=blocks(fn)
    have=[n for n,_ in bl]
    if names is not None:
        for n in names:
            assert n in have,(fn,n)
    for n,t in bl:
        if (names is None or n in names) and n not in excl:
            out.append(t)
    return '\n'.join(out)
parts=[]
parts.append(pick('Model.lean'))
parts.append('open scoped Classical ENNReal\n')
parts.append(pick('ClauseCombinatorics.lean'))
parts.append(pick('FirstFailure.lean'))
parts.append(pick('BlockKilling.lean',['rate_toReal']))
parts.append(pick('MarkovReplacement.lean',['favg','prefixLaw']))
parts.append(pick('Moments.lean'))
parts.append(pick('FiniteVariance.lean',['integral_uniform','fvariance','variance_uniform','finiteSAT','finiteTime','finiteSAT_stream','sum_fin_indicator_lt','finiteTime_stream']))
parts.append(pick('CapBridge.lean',None,excl=('uncapped_variance_upper',)))
parts.append(pick('FailureWindows.lean',['cap_variance_finite']))
hdr='''import Mathlib

/-!
# Cap-removal machinery for the random k-SAT hitting time

The declarations in this file are copied verbatim (selected declarations only, namespace
changed from `OAI.RandomKSAT` to `F235.RandomKSAT`) from the openai/math Lean library,
directory `OAI/Probability/SATVariance/` (files `Model`, `ClauseCombinatorics`,
`FirstFailure`, `BlockKilling`, `MarkovReplacement`, `Moments`, `FiniteVariance`,
`CapBridge`, `FailureWindows`), which is distributed under the Apache License 2.0.
They provide the infinite product model and the comparison between the capped and the
uncapped hitting time.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace F235

noncomputable section

open MeasureTheory ProbabilityTheory

namespace RandomKSAT

'''
ftr='''
end RandomKSAT

end

end F235
'''
open('/home/claude/f235/F235/Upstream.lean','w').write(hdr+'\n'.join(parts)+ftr)
