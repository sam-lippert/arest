# What is said of an app

Object Type(.Name) is an entity type.
Fact Type(.Reading) is an entity type.
Event Type is a subtype of Fact Type.
Domain(.Name) is an entity type.
Description is a value type.
Domain has Description.
Domain has Access.
Access is a value type.

## Where an instance stands

Status(.Name) is an entity type.
State Machine Definition(.Name) is an entity type.
Transition(.Name) is an entity type.
Guard(.Name) is an entity type.
State Machine Definition is for Object Type.
Status is initial in State Machine Definition.
Status is terminal in State Machine Definition.
Transition is defined in State Machine Definition.
Transition is from Status.
Transition is to Status.
Transition is triggered by Event Type.
Guard references Fact Type.
Guard guards Transition.
