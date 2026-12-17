"""Contrôle strict de la migration 161, avant promotion."""
import sys,re,json
from pathlib import Path as P
import theorie as t
pending=P('temp/migration161-pending.json')

def compare_graph(old,new,mapping):
    def m(x):return mapping.get(x,x)
    expected={m(k):dict(direct=sorted(map(m,v['direct'])),closure=sorted(map(m,v['closure'])),
        dependents=sorted(map(m,v['dependents'])),redundant={m(a):sorted(map(m,b)) for a,b in v['redundant'].items()},
        globalMathlib=v['globalMathlib']) for k,v in old.items()}
    t.require(expected==new,'Graphe différent modulo renommage')

def compare_rows(old,new,mapping, baseline=False):
    inverse={v:k for k,v in mapping.items()}
    pairs=sorted([('_private.'+v+'.','_private.'+k+'.') for k,v in mapping.items() if k!=v],key=lambda p:-len(p[0]))
    pattern=re.compile('|'.join(re.escape(a) for a,b in pairs)) if pairs else None
    translations=dict(pairs)
    def norm(s):
        return pattern.sub(lambda m:translations[m[0]],s) if pattern else s
    def mod(m):return inverse.get(m,m)
    def flatten(rows,newside):
        result={}
        for n,x in rows.items():
            for v in x['variants'] or [x]:
                key=(mod(v['module']) if newside else v['module'],norm(n) if newside else n)
                t.require(key not in result,'Collision normalisée '+str(key))
                result[key]=v
        return result
    a,b=flatten(old,False),flatten(new,True)
    diffs=[dict(missing=list(x)) for x in sorted(a.keys()-b.keys())]+[dict(added=list(x)) for x in sorted(b.keys()-a.keys())]
    raw=[]
    for key in sorted(a.keys()&b.keys()):
        x,y=a[key],b[key]
        fields=['kind','chosenKind','private','located','instance','structure','body','sameType','sameBody','doc']
        check={f:(x[f],y[f]) for f in fields}
        check['owner']=(x['owner'],mod(y['owner']))
        check['signature']=(x['signature'],norm(y['signature']))
        for f in ('typeDeps','bodyDeps','axioms','extra'):
            check[f]=(sorted(x[f]),sorted(norm(z) for z in y[f]))
        check['typeHash']=(x['typeHash'],y['typeHash'] if baseline else y['normalTypeHash'])
        if not baseline:
            check['bodyHash']=(x['bodyHash'],y['normalBodyHash'])
            if x['typeHash']!=y['typeHash'] or x['bodyHash']!=y['bodyHash']:
                raw.append(dict(module=key[0],name=key[1],typeChanged=x['typeHash']!=y['typeHash'],bodyChanged=x['bodyHash']!=y['bodyHash']))
        diff={k:[u,v] for k,(u,v) in check.items() if u!=v}
        if diff:diffs.append(dict(module=key[0],name=key[1],fields=diff))
    return dict(occurrences_old=len(a),occurrences_new=len(b),distinct_old=len(old),distinct_new=len(new),differences=diffs,rawHashChanges=raw)

def guard(folder,rows,initial,env):
    p=t.load(pending); base=P(p['baseline'])
    for f,h in p['hashes'].items():t.require(t.sha(base/f)==h,'Référence modifiée '+f)
    t.require(initial==p['candidate'],'État candidat différent')
    t.require(env==t.load(base/'environment.json'),'Environnement différent')
    mapping=t.layout()['old_to_new']
    compare_graph(t.load(base/'imports.json'),t.load(folder/'imports.json'),mapping)
    names=t.selected(t.sources())
    t.require(names==set(t.load(base/'names.json')),'Noms historiques différents')
    old=t.load(base/'rows.json')
    result=compare_rows(old,rows,mapping)
    t.dump(folder/'migration161.json',result)
    print('COMPARAISON_161', {k:v for k,v in result.items() if k not in ('differences','rawHashChanges')},
        'écarts',len(result['differences']),'empreintes brutes modifiées',len(result['rawHashChanges']),flush=True)
    if result['differences']:print('Premiers écarts',json.dumps(result['differences'][:3],ensure_ascii=False)[:2400])
    t.require(not result['differences'],'Différences à examiner : '+str(folder/'migration161.json'))
    t.require(result['distinct_old']==result['distinct_new']==4487 and result['occurrences_old']==result['occurrences_new']==4512,'Effectifs différents')
    t.require(t.load(t.latest)==p['oldPointer'],'Rapport de référence remplacé prématurément')
    print('MIGRATION_161_COMPARAISON=OK',flush=True)

if __name__=='__main__':
    try:
        t.require(pending.is_file(),'Pas de migration en attente')
        folder=t.validate(guard=guard)
        pending.rename(folder/'migration161-pending-completed.json')
        print('LOT_161=COMPILATION_ET_COMPARAISON_CONSOLIDEES_OK',folder)
    except Exception as e:
        print('LOT_161=NON_PROMU',type(e).__name__,e)
        sys.exit(1)
