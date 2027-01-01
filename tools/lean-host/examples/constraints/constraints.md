# Every kind of constraint, in the words of the sources: Halpin 2001 (chapters 4 to 7), "Automated Verbalization for ORM 2" and NORMA

## Values: single ones, ranges open and closed, of a type and of a role

Movie(.Title) is an entity type.
Fitness Rating is a value type.
The possible values of Fitness Rating are at least 1 to at most 10.
Celsius is a value type.
The possible values of Celsius are at least -273.15 and below 0.
Height is a value type.
Mark is a value type.
The possible values of Mark are [0..100], 'absent'.
Share is a value type.
The possible values of Share are (0..1].
Grade is a value type.
The possible values of Grade are 'A' to 'C', 'F'.
Score is a value type.
Person(.Name) is an entity type.
Person has Fitness Rating.
Person has Height.
The possible values of Person.height(cm) are [20..270].
Person has Mark.
Person holds Share.
Person got Grade.
Person got Score in Movie.
The possible values of Score in Person got Score in Movie are above 0 to below 5, 10.
Freezer(.Nr) is an entity type.
Freezer is at Celsius.
Weight is a value type.
Person has Weight.
It is obligatory that the possible values of Person.weight are at least 1 to at most 200.
Room Nr is a value type.
Building(.Nr) is an entity type.
The possible values of Room Nr are at least 100.
Room(.Building, .Room Nr) is an entity type.
Room has Seat Count.
Seat Count is a value type.

## Uniqueness, within a fact type and across fact types

Country(.Code) is an entity type.
Year is a value type.
Person was born in Country.
For each Person, it is impossible that that Person was born in more than one Country.
Person is a citizen of Country.
Each Person, Country combination occurs at most once in the population of Person is a citizen of Country.
Person played for Country in Year.
In each population of Person played for Country in Year, each Person, Year combination occurs at most once.
Employee(.Emp Nr) is an entity type.
Employee has Extension.
Extension is a value type.
Employee is in Building.
Context: Employee is in Building; Employee has Extension.
In this context, each Building, Extension combination is associated with at most one Employee.
State(.Id) is an entity type.
State is in Country.
State Code is a value type.
State has State Code.
For each Country and State Code, at most one State is in that Country and has that State Code.

## Mandatory roles

Doctor(.Name) is an entity type.
Doctor has Phone Nr.
Phone Nr is a value type.
Doctor is on call.
It is impossible that any Doctor has no Phone Nr.
Vehicle(.Vin) is an entity type.
Dealer(.Name) is an entity type.
Vehicle was sold by Dealer.
Vehicle is rented.
Vehicle is red.
Each Vehicle was sold by some Dealer or is rented.

## How often, and how many

Paper(.Paper Nr) is an entity type.
Reviewer(.Name) is an entity type.
Paper is reviewed by Reviewer.
Each Paper in the population of "Paper is reviewed by Reviewer" occurs there at least 2 and at most 3 times.
Each Reviewer in the population of "Paper is reviewed by Reviewer" occurs there at most 2 times.
Panel(.Name) is an entity type.
Reviewer sat on Panel in Year.
Each Reviewer, Panel combination in the population of "Reviewer sat on Panel in Year" occurs there exactly 2 times.
Jury(.Name) is an entity type.
Jury has as member Person.
Each Jury has as member exactly 3 instances of Person.
Advisor(.Name) is an entity type.
Advisor works in Country.
Each population of Advisor contains at most 2 instances.
Politician(.Name) is an entity type.
Politician is president.
For each population of "Politician is president", the number of Politician instances is at most 1.

## Rings

Person is a parent of Person.
No Person may cycle back to itself via one or more traversals through Person is a parent of Person.
Person is a sibling of Person.
No Person is a sibling of itself.
If Person1 is a sibling of Person2 then Person2 is a sibling of Person1.
Person is a father of Person.
If Person1 is a father of Person2 then it is impossible that Person2 is a father of Person1.
Set(.Name) is an entity type.
Set includes Set.
If Set1 includes Set2 and Set1 is not Set2 then it is impossible that Set2 includes Set1.
Person is a mother of Person.
If Person1 is a mother of Person2 and Person2 is a mother of Person3 then it is impossible that Person1 is a mother of Person3.
Person is older than Person.
Person is older than Person is transitive.
Person knows Person.
Person knows Person is reflexive.
Person equals Person.
Person equals Person is purely reflexive.
Part(.Nr) is an entity type.
Part directly contains Part.
Part directly contains Part is strongly intransitive.

## Subset, equality and exclusion

Person drives Vehicle.
Person has Licence Nr.
Licence Nr is a value type.
If some Person drives some Vehicle then that Person has some Licence Nr.
Person was paid in Year.
Person worked in Year.
For each Person and Year, that Person worked in that Year if and only if that Person was paid in that Year.
Patient(.Nr) is an entity type.
Patient has systolic- Pressure.
Patient has diastolic- Pressure.
Pressure is a value type.
Patient has Pulse.
Pulse is a value type.
For each Patient, all or none of the following hold: that Patient has some systolic Pressure; that Patient has some diastolic Pressure.
Book(.Isbn) is an entity type.
Person wrote Book.
Person reviewed Book.
No Person wrote and reviewed the same Book.
Account(.Nr) is an entity type.
Account is open.
Account is closed.
Account is held by Person.
For each Account, exactly one of the following holds: that Account is open; that Account is closed.
Tutor is a subtype of Person.
Student is a subtype of Person.
Tutor, Student are mutually exclusive subtypes of Person.
Tutor teaches Year.
Student enrolled in Year.

## A join, and a comparison of values

Project(.Name) is an entity type.
Start Date is a value type.
End Date is a value type.
Project has Start Date.
Each Project has at most one Start Date.
Project has End Date.
Each Project has at most one End Date.
For each Project, existing endDate >= startDate.

## What ought to be

Person smokes.
It is forbidden that some Person smokes.
Person is married to Person.
It is obligatory that each Person is married to at most one Person.

## Changes, by the old value and the new

Salary is a value type.
Employee has Salary.
Each Employee has at most one Salary.
For each Employee, new salary >= old salary.
Age Status is a value type.
The possible values of Age Status are 'child', 'adult'.
Citizen(.Nr) is an entity type.
Citizen has Age Status.
Each Citizen has at most one Age Status.
For each Citizen, in case old ageStatus = 'child': new ageStatus = 'adult' end cases.
Marital Status is a value type.
Citizen has Marital Status.
Each Citizen has at most one Marital Status.
For each Citizen,
  in case old maritalStatus =
    'single': new maritalStatus = 'married'
    'married': new maritalStatus in ('widowed', 'divorced')
    'widowed': new maritalStatus = 'married'
    'divorced': new maritalStatus = 'married'
  end cases.
