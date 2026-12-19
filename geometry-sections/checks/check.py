# Count lines by incidences with a 57-point plane.
inside=[i for i in range(2851) if 8*i+(2850-i)==57*57]
assert inside==[57]
print(inside[0],2850-inside[0])
