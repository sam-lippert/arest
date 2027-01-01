# Scheduling

<!-- Exercises: temporal value types, recurrence patterns, availability (ternary),
booking (objectification with spanning UC), conflict detection via constraints,
transitive ring constraints. -->

## Entity Types

Room(.Room Number) is an entity type.
Meeting(.Meeting Id) is an entity type.
Attendee(.Email) is an entity type.
Weekday(.Weekday Name) is an entity type.

## Value Types

Room Number is a value type.
Meeting Id is a value type.
Email is a value type.
Meeting Title is a value type.
Start Time is a value type.
End Time is a value type.
Weekday Name is a value type.
  The possible values of Weekday Name are 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday'.
Hour is a value type.
  The possible values of Hour are 0 to 23.
Attendee Count is a value type.
Capacity is a value type.
Floor is a value type.
Room Name is a value type.
Recurrence is a value type.
  The possible values of Recurrence are 'none', 'daily', 'weekly', 'biweekly', 'monthly'.

## Readings

### Room

Room has Room Name.
  Each Room has exactly one Room Name.

Room has Capacity.
  Each Room has exactly one Capacity.

Room has Floor.
  Each Room has at most one Floor.

<!-- A ternary: three things in one fact, which no two of them say. -->

Room is open on Weekday at Hour.
  In each population of Room is open on Weekday at Hour, each Room, Weekday, Hour combination occurs at most once.

### Meeting

Meeting has Meeting Title.
  Each Meeting has exactly one Meeting Title.

Meeting has Start Time.
  Each Meeting has exactly one Start Time.

Meeting has End Time.
  Each Meeting has exactly one End Time.

Meeting has Recurrence.
  Each Meeting has exactly one Recurrence.

Meeting is organized by Attendee.
  Each Meeting is organized by exactly one Attendee.

Meeting is held in Room.
  In each population of Meeting is held in Room, each Meeting, Room combination occurs at most once.

Attendee is invited to Meeting.
  In each population of Attendee is invited to Meeting, each Attendee, Meeting combination occurs at most once.

Attendee is required for Meeting.

### Booking

<!-- An objectification: that a meeting is held in a room is a thing of its own, which can be confirmed. A meeting
may be held in several rooms. Where it had at most one, the confirmation would be the meeting's. -->

Booking objectifies "Meeting is held in Room".

Booking is confirmed.

## Constraints

For each Meeting, if that Meeting has some Start Time and that Meeting has some End Time then that Start Time is before that End Time.

If some Attendee is required for some Meeting then that Attendee is invited to that Meeting.

<!-- No room is taken twice at a time: a meeting that starts while another is held there is refused. -->

It is impossible that some Meeting1 is held in some Room and some Meeting2 is held in that Room and that Meeting1 is different from that Meeting2 and that Meeting1 has some Start Time1 and that Meeting2 has some Start Time2 and that Meeting2 has some End Time and that Start Time1 is at least that Start Time2 and that Start Time1 is before that End Time.

### A transitive ring: who has a superior's superior has that one as a superior too

Attendee is senior to Attendee.
  If Attendee1 is senior to Attendee2 and Attendee2 is senior to Attendee3 then Attendee1 is senior to Attendee3.
  No Attendee is senior to itself.

## Derivation Rules

Meeting has Attendee Count. *
  Each Meeting has at most one Attendee Count.
* Meeting has Attendee Count iff Attendee Count is the count of Attendee where that Attendee is invited to that Meeting.

Booking is too small. *
* Booking is too small iff that Booking involves some Meeting and that Booking involves some Room and that Meeting has some Attendee Count and that Room has some Capacity and that Attendee Count is greater than that Capacity.

It is forbidden that some Booking is too small.
