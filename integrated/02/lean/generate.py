from pathlib import Path
import csv
def v(t):return '⟨'+','.join(map(str,t))+'⟩'
out=Path("Reentry.in").read_text()
for n,w,t,s in [(18,(896,1287,505),(872,1303,503),'(3,2) (3,1) (7,1)'),(26,(2861,4125,1632),(2810,4159,1629),'(3,2) (3,1) (12,1)'),(40,(10881,15805,6289),(10746,15862,6283),'(4,1) (19,4) (17,3)')]:
 rows=[v(r[2:5]) for r in csv.reader(open('../replica/data/triples.csv')) if int(r[0])==n]
 assert v(t) in rows and v(w) in rows
 out+=f"""
def rows{n} : List V := [{', '.join(rows)}]
theorem return{n} {{P : V → Prop}} (c : Cover rows{n} P) :
    Returns P {v(w)} {s} := by
  apply transfer (v := {v(t)}) c
  decide +kernel

theorem concrete{n} :
    Returns (fun z => z ∈ rows{n}) {v(w)} {s} :=
  return{n} (selfCover _)
#print axioms concrete{n}
"""
Path('Reentry.lean').write_text(out+'end ReturnAudit\n')
