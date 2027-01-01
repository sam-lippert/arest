# Task Management

<!-- Exercises: assignment (ternary), priority enum, due dates, tags (M:N),
comments (parent-child), subset constraints, ring constraints (blocking),
multiple state machines, Mealy verbs, derivation rules. -->

## Entity Types

Task(.Task Id) is an entity type.
Project(.Project Code) is an entity type.
Person(.Username) is an entity type.
Comment(.id) is an entity type.
Milestone(.Milestone Name) is an entity type.

## Value Types

Task Id is a value type.
Project Code is a value type.
Username is a value type.
Milestone Name is a value type.
Title is a value type.
Display Name is a value type.
Description is a value type.
Body is a value type.
Priority is a value type.
  The possible values of Priority are 'critical', 'high', 'medium', 'low'.
Effort is a value type.
  The possible values of Effort are '1', '2', '3', '5', '8', '13'.
Due Date is a value type.
Tag is a value type.
Completion Percent is a value type.
Done Count is a value type.
Total Count is a value type.
Hours is a value type.

## Readings

### Project

Project has Title.
  Each Project has exactly one Title.

Project has Description.
  Each Project has at most one Description.

### Person

Person has Display Name.
  Each Person has exactly one Display Name.

### Task

Task has Title.
  Each Task has exactly one Title.

Task has Body.
  Each Task has at most one Body.

Task has Priority.
  Each Task has exactly one Priority.

Task has Effort.
  Each Task has at most one Effort.

Task has Due Date.
  Each Task has at most one Due Date.

Task belongs to Project.
  Each Task belongs to exactly one Project.

Task is assigned to Person.
  Each Task is assigned to at most one Person.
  It is possible that some Person is assigned more than one Task.

<!-- A ternary: of a person and a task there is one number of hours. -->

Person worked on Task for Hours.
  For each Person and Task, that Person worked on that Task for at most one Hours.

Task is prioritized.
Task is started.
Task is submitted for review.
Task is approved.
Task is rejected.

<!-- A process does not loop: the work that is left of a rejected task, or comes up after a task is done, is a task of
its own. -->

Task follows up Task.
  Each Task follows up at most one Task.
  Task follows up Task is acyclic.

Task has Tag.
  It is possible that some Task has more than one Tag.
  In each population of Task has Tag, each Task, Tag combination occurs at most once.

Task blocks Task.
  In each population of Task blocks Task, each Task, Task combination occurs at most once.
  Task blocks Task is irreflexive.

Task has parent Task.
  Each Task has at most one parent Task.
  Task has parent Task is acyclic.

### Comment

Comment is on Task.
  Each Comment is on exactly one Task.

Comment has Body.
  Each Comment has exactly one Body.

Comment is by Person.
  Each Comment is by exactly one Person.

Comment replies to Comment.
  Each Comment replies to at most one Comment.
  No Comment replies to itself.
  If Comment1 replies to Comment2 and Comment2 replies to Comment3 then it is impossible that Comment1 replies to Comment3.

### Milestone

Milestone belongs to Project.
  Each Milestone belongs to exactly one Project.

Milestone has Due Date.
  Each Milestone has at most one Due Date.

Milestone has Done Count. *
  Each Milestone has at most one Done Count.

Milestone has Total Count. *
  Each Milestone has at most one Total Count.

Milestone has Completion Percent. *
  Each Milestone has at most one Completion Percent.

Task targets Milestone.
  Each Task targets at most one Milestone.

## Constraints

Task blocks Task is acyclic.

<!-- A subset between two fact types: who works on a task is who it is assigned to. -->

It is obligatory that if some Person worked on some Task for some Hours then that Task is assigned to that Person.

It is obligatory that each Task has some Effort.

## Derivation Rules

<!-- Each step is a fact type of its own, so each can be asked for and explained. Without a task a milestone has the
Total Count 0, and nothing is divided by 0, so it has no percentage. -->

* Milestone has Done Count iff Done Count is the count of Task where that Task targets that Milestone and that Task is currently in Status 'Done'.

* Milestone has Total Count iff Total Count is the count of Task where that Task targets that Milestone.

* Milestone has Completion Percent iff that Milestone has some Done Count and that Milestone has some Total Count and some Value1 is that Done Count times Value '100' and that Completion Percent is that Value1 divided by that Total Count.

Task is blocked. *
* Task1 is blocked iff some Task2 blocks that Task1 and it is not true that that Task2 is currently in Status 'Done'.

## Instance Facts

### Task State Machine

State Machine Definition 'Task' is for Object Type 'Task'.
Status 'Backlog' is initial in State Machine Definition 'Task'.
Status 'Done' is terminal in State Machine Definition 'Task'.
Status 'Rejected' is terminal in State Machine Definition 'Task'.

Transition 'prioritize' is defined in State Machine Definition 'Task'.
Transition 'prioritize' is from Status 'Backlog'.
Transition 'prioritize' is to Status 'Todo'.
Transition 'prioritize' is triggered by Event Type 'Task is prioritized'.

Transition 'start' is defined in State Machine Definition 'Task'.
Transition 'start' is from Status 'Todo'.
Transition 'start' is to Status 'In Progress'.
Transition 'start' is triggered by Event Type 'Task is started'.

Transition 'review' is defined in State Machine Definition 'Task'.
Transition 'review' is from Status 'In Progress'.
Transition 'review' is to Status 'In Review'.
Transition 'review' is triggered by Event Type 'Task is submitted for review'.

Transition 'approve' is defined in State Machine Definition 'Task'.
Transition 'approve' is from Status 'In Review'.
Transition 'approve' is to Status 'Done'.
Transition 'approve' is triggered by Event Type 'Task is approved'.

Transition 'reject' is defined in State Machine Definition 'Task'.
Transition 'reject' is from Status 'In Review'.
Transition 'reject' is to Status 'Rejected'.
Transition 'reject' is triggered by Event Type 'Task is rejected'.
