# Notifications

<!-- Exercises: event-driven fact creation, channels (an OR constraint requiring at least one),
delivery-tracking state machine, user preferences, deontic permissions,
and the open-world assumption. -->

## Entity Types

Notification(.Notification Id) is an entity type.
Channel(.Channel Code) is an entity type.
Preference(.id) is an entity type.

## Value Types

Notification Id is a value type.
Channel Code is a value type.
Channel Name is a value type.
Subject is a value type.
Description is a value type.
Message Body is a value type.
Recipient Email is a value type.
Sent At is a value type.
Read At is a value type.
Urgency is a value type.
  The possible values of Urgency are 'low', 'normal', 'high', 'critical'.

## Readings

### Notification

Notification has Subject.
  Each Notification has exactly one Subject.

Notification has Message Body.
  Each Notification has exactly one Message Body.

Notification has Recipient Email.
  Each Notification has exactly one Recipient Email.

Notification has Urgency.
  Each Notification has exactly one Urgency.

Notification has Sent At.
  Each Notification has at most one Sent At.

Notification has Read At.
  Each Notification has at most one Read At.

Notification is delivered via Channel.
  Each Notification is delivered via at least one Channel.
  In each population of Notification is delivered via Channel, each Notification, Channel combination occurs at most once.

Notification is being sent.
Notification is accepted for delivery.
Notification is delivered.
Notification is read.
Notification could not be sent.

<!-- A process does not loop: what is sent again is a notification of its own. -->

Notification retries Notification.
  Each Notification retries at most one Notification.
  Notification retries Notification is acyclic.

### Channel

Channel has Channel Name.
  Each Channel has exactly one Channel Name.

Channel has Description.
  Each Channel has at most one Description.

### Preference

Preference is for Recipient Email.
  Each Preference is for exactly one Recipient Email.

Preference enables Channel.
  Each Preference enables at least one Channel.

Preference has least Urgency.
  Each Preference has at most one least Urgency.

## Constraints

It is possible that some Notification is delivered via more than one Channel.

<!-- Nobody is written to who has not said how: an obligation, so such a Notification is accepted with a warning. -->

It is obligatory that if some Notification has some Recipient Email then some Preference is for that Recipient Email.

<!-- What is not said is not known: a Notification without Read At may have been read. Only what a rule
derives, or a constraint demands, is concluded from what is there. -->

## Instance Facts

Channel 'email' has Channel Name 'Email'.
Channel 'email' has Description 'Standard email delivery'.

Channel 'sms' has Channel Name 'SMS'.
Channel 'sms' has Description 'Text message delivery'.

Channel 'push' has Channel Name 'Push'.
Channel 'push' has Description 'Mobile push notification'.

Channel 'webhook' has Channel Name 'Webhook'.
Channel 'webhook' has Description 'HTTP webhook callback'.

### Notification State Machine

State Machine Definition 'Notification' is for Object Type 'Notification'.
Status 'Queued' is initial in State Machine Definition 'Notification'.
Status 'Read' is terminal in State Machine Definition 'Notification'.
Status 'Failed' is terminal in State Machine Definition 'Notification'.

Transition 'send' is defined in State Machine Definition 'Notification'.
Transition 'send' is from Status 'Queued'.
Transition 'send' is to Status 'Sending'.
Transition 'send' is triggered by Event Type 'Notification is being sent'.

Transition 'confirm-sent' is defined in State Machine Definition 'Notification'.
Transition 'confirm-sent' is from Status 'Sending'.
Transition 'confirm-sent' is to Status 'Sent'.
Transition 'confirm-sent' is triggered by Event Type 'Notification is accepted for delivery'.

Transition 'confirm-delivery' is defined in State Machine Definition 'Notification'.
Transition 'confirm-delivery' is from Status 'Sent'.
Transition 'confirm-delivery' is to Status 'Delivered'.
Transition 'confirm-delivery' is triggered by Event Type 'Notification is delivered'.

Transition 'mark-read' is defined in State Machine Definition 'Notification'.
Transition 'mark-read' is from Status 'Delivered'.
Transition 'mark-read' is to Status 'Read'.
Transition 'mark-read' is triggered by Event Type 'Notification is read'.

Transition 'fail-sending' is defined in State Machine Definition 'Notification'.
Transition 'fail-sending' is from Status 'Sending'.
Transition 'fail-sending' is to Status 'Failed'.
Transition 'fail-sending' is triggered by Event Type 'Notification could not be sent'.
