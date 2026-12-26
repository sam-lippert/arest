import Ast.English
/-! `examples/university.md` as Lean: its sentences are the source. -/
namespace University

Domain(.Name) is an entity type.
Description is a value type.
Domain has Description.
  Each Domain has at most one Description.

Domain 'university' has Description 'The academic staff of Figure 9.'.

Academic(.empNr) is an entity type.
Dept(.name) is an entity type.
Building(.bldgNr) is an entity type.
RoomNr is a value type.
Room(.Building, .RoomNr) is an entity type.
Extension(.extNr) is an entity type.
Rank(.code) is an entity type.
  The possible values of Rank are 'P', 'SL', 'L'.
AccessLevel(.code) is an entity type.
  The possible values of AccessLevel are 'INT', 'NAT', 'LOC'.
Date(.mdy) is an entity type.
Degree(.code) is an entity type.
University(.code) is an entity type.
Subject(.code) is an entity type.
Rating(.nr) is an entity type.
  The possible values of Rating are '1', '2', '3', '4', '5', '6', '7'.
Committee(.name) is an entity type.
Chair(.name) is an entity type.
MoneyAmt(.usd) is an entity type.
EmpName is a value type.
BldgName is a value type.
PhoneNr is a value type.
Quantity is a value type.

Building has BldgName.
  Each Building has exactly one BldgName.
  For each BldgName, at most one Building has that BldgName.
Room is in Building.
  Each Room is in exactly one Building.
Room has RoomNr.
  Each Room has exactly one RoomNr.
For each Building and RoomNr, at most one Room is in that Building and has that RoomNr.
Academic has EmpName.
  Each Academic has exactly one EmpName.
Academic works for Dept.
  Each Academic works for exactly one Dept.
For each Dept and EmpName, at most one Academic works for that Dept and has that EmpName.
Academic occupies Room.
  Each Academic occupies exactly one Room.
Academic uses Extension.
  Each Academic uses exactly one Extension.
  For each Extension, at most one Academic uses that Extension.
Academic has Rank.
  Each Academic has exactly one Rank.
Rank ensures AccessLevel.
  Each Rank ensures exactly one AccessLevel.
Academic is tenured.
Academic is contracted till Date.
  Each Academic is contracted till at most one Date.
For each Academic, exactly one of the following holds: that Academic is tenured; that Academic is contracted till some Date.
Academic obtained Degree from University.
  For each Academic and Degree, that Academic obtained that Degree from at most one University.
  Each Academic obtained some Degree from some University.
Academic teaches Subject.
  Each Academic, Subject combination occurs at most once in the population of Academic teaches Subject.
Teaching objectifies "Academic teaches Subject".
Teaching gets Rating.
  Each Teaching gets at most one Rating.

Teacher is a subtype of Academic.
Professor is a subtype of Academic.
TeachingProf is a subtype of Teacher.
TeachingProf is a subtype of Professor.
* Each Teacher is an Academic that teaches some Subject.
* Each Professor is an Academic that has Rank 'P'.
* Each TeachingProf is both a Teacher and a Professor.
Teacher is audited by Teacher.
  Each Teacher is audited by exactly one Teacher.
  No Teacher is audited by itself.
TeachingProf serves on Committee.
  Each TeachingProf, Committee combination occurs at most once in the population of TeachingProf serves on Committee.
Professor holds Chair.
  Each Professor holds exactly one Chair.
  For each Chair, at most one Professor holds that Chair.
Dept is headed by Professor.
  Each Dept is headed by exactly one Professor.
  For each Professor, at most one Dept is headed by that Professor.
If some Dept is headed by some Professor then that Professor works for that Dept.
Dept has head with home- PhoneNr.
  Each Dept has head with exactly one home- PhoneNr.
Dept has teaching budget of MoneyAmt.
  Each Dept has teaching budget of exactly one MoneyAmt.
Dept has research budget of MoneyAmt.
  Each Dept has research budget of exactly one MoneyAmt.

Extension provides AccessLevel. *
* Extension provides AccessLevel iff some Academic uses that Extension and that Academic has some Rank and that Rank ensures that AccessLevel.
Dept employs academics of Rank in Quantity. *
* Dept1 employs academics of Rank1 in Quantity iff Quantity is the count of Academic1 where Academic1 works for Dept1 and Academic1 has Rank1.

#print «For each Dept and EmpName, at most one Academic works for that Dept and has that EmpName.»
#print «For each Academic, exactly one of the following holds: that Academic is tenured; that Academic is contracted till some Date.»
#print «* Each Teacher is an Academic that teaches some Subject.»
#print «If some Dept is headed by some Professor then that Professor works for that Dept.»
#print «The possible values of Rank are 'P', 'SL', 'L'.»
#check «For each Dept and EmpName, at most one Academic works for that Dept and has that EmpName.».stands
#print axioms «* Dept1 employs academics of Rank1 in Quantity iff Quantity is the count of Academic1 where Academic1 works for Dept1 and Academic1 has Rank1.».stands
#say «For each Dept and EmpName, at most one Academic works for that Dept and has that EmpName.»

end University
