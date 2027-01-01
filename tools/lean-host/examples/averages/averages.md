# The functions over a population (Halpin 2001, section 11.10)

Domain 'averages' has Description 'Halpin 2001, section 11.10: count, sum, avg, min and max.'.

Student(.Name) is an entity type.
Subject(.Code) is an entity type.
Group(.Nr) is an entity type.
Score is a value type.
  The data type of Score is integer.
Mean is a value type.
  The data type of Mean is decimal.
Weight is a value type.
  The data type of Weight is decimal.

Student is in Group.
  Each Student is in at most one Group.
Student scored Score in Subject.
  For each Student and Subject, that Student scored at most one Score in that Subject.
Student weighs Weight.
  Each Student weighs at most one Weight.

## Each member counts once, so two Students with one Score are two in the average of the Subject

Subject has Mean. *
  Each Subject has at most one Mean.
* Subject has Mean iff Mean is the average of Score where some Student scored that Score in that Subject.

Student averages Mean. *
  Each Student averages at most one Mean.
* Student averages Mean iff Mean is the average of Score where that Student scored that Score in some Subject.

Group weighs Mean. *
  Each Group weighs at most one Mean.
* Group weighs Mean iff Mean is the average of Weight where some Student is in that Group and that Student weighs that Weight.

## A rule reads the average as it reads another number

Student is ahead in Subject. *
* Student is ahead in Subject iff that Student scored some Score in that Subject and that Subject has some Mean and that Score is greater than that Mean.
