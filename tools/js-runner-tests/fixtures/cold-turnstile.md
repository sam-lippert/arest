Domain 'entrance' has Description 'A turnstile at an entrance.'.

Turnstile(.id) is an entity type.
Turnstile is independent.
Turnstile is powered.
Turnstile is active. *
* Turnstile is active if that Turnstile is powered.
Turnstile is stopped.
Badge is an entity type.
Badge is issued.
Badge is endorsed.
Badge is valid. *
* Badge is valid if that Badge is issued.
Badge opens Turnstile.
State Machine Definition 'entry' is for Object Type 'Turnstile'.
Status 'latched' is initial in State Machine Definition 'entry'.
Transition 'admit badge' is defined in State Machine Definition 'entry'.
Transition 'admit badge' is from Status 'latched'.
Transition 'admit badge' is to Status 'unlatched'.
Transition 'admit badge' is triggered by Event Type 'Badge opens Turnstile'.
Guard 'badge check' guards Transition 'admit badge'.
Guard 'badge check' references Fact Type 'BadgeIsValid'.
Guard 'badge check' references Fact Type 'BadgeIsEndorsed'.
Guard 'power check' guards Transition 'admit badge'.
Guard 'power check' references Fact Type 'TurnstileIsActive'.
Transition 'stop turnstile' is defined in State Machine Definition 'entry'.
Transition 'stop turnstile' is from Status 'latched'.
Transition 'stop turnstile' is to Status 'halted'.
Transition 'stop turnstile' is triggered by Event Type 'Turnstile is stopped'.

Turnstile 'gate-0' is powered.
Turnstile 'gate-1' is powered.
Turnstile 'gate-2' is powered.
Turnstile 'gate-3' is powered.
Turnstile 'gate-1' is stopped.
Badge 'valid' is issued.
Badge 'valid' is endorsed.
Badge 'invalid' is endorsed.
Badge 'valid' opens Turnstile 'gate-2'.
Badge 'invalid' opens Turnstile 'gate-3'.
