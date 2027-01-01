# A count is a function over a population, which may be empty (Halpin 2001, sections 2.2 and 11.10)

Domain 'counts' has Description 'Halpin 2001, sections 2.2 and 11.10.'.

Player(.Name) is an entity type.
Team(.Name) is an entity type.
Captain is a subtype of Player.
  * Each Captain is a Player who leads some Team.
Round(.Nr) is an entity type.
City(.Name) is an entity type.
Grade is a value type.
Size is a value type.
  The data type of Size is integer.
Points is a value type.
  The data type of Points is integer.
Total is a value type.
  The data type of Total is integer.

Player plays for Team.
  Each Player plays for at most one Team.
Player leads Team.
  Each Player leads at most one Team.
  For each Team, at most one Player leads that Team.
Player is injured.
Player has Grade.
  Each Player has at most one Grade.
Team is from City.
  Each Team is from at most one City.
Team scored Points in Round.
  For each Team and Round, that Team scored at most one Points in that Round.

## One clause says what is counted

Team has Size. *
  Each Team has at most one Size.
* Team has Size iff Size is the count of Player where that Player plays for that Team.

## More than one

Team fields Size. *
  Each Team fields at most one Size.
* Team fields Size iff Size is the count of Player where that Player plays for that Team and that Player is not injured.

## For each of two things, one of them a value

Team has Size in Grade. *
  For each Team and Grade, that Team has at most one Size in that Grade.
* Team has Size in Grade iff Size is the count of Player where that Player plays for that Team and that Player has that Grade.

## Of a subtype

Captain misses Size. *
  Each Captain misses at most one Size.
* Captain misses Size iff Size is the count of Player where that Captain leads some Team and that Player plays for that Team and that Player is injured.

## Of those alone of whom a condition holds

City sends Size. *
  Each City sends at most one Size.
* City sends Size iff some Team is from that City and that Team scored some Points in some Round and Size is the count of Player where some Team1 is from that City and that Player plays for that Team1.

## A sum of nothing is no number

Team scored Total. *
  Each Team scored at most one Total.
* Team scored Total iff Total is the sum of Points where that Team scored that Points in some Round.
