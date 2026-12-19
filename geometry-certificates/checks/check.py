errors=[400*2793-49*57*d for d in [*range(321),400]]
assert min(e for e in errors if e)==223440
assert errors[-1]==0 and errors[-2]*5==400*2793
print(errors[-3:])
