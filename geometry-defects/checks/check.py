admissible=[p for p in range(401) if p*(400-p)==0]
assert admissible==[0,400] and not {0,8,57}&{1}
print('possible point-row counts',admissible)
