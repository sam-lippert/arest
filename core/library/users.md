# Who may do what

<!-- An app that speaks of a User has these readings. A caller may do what is granted to them, to an access role they
have, or to any user. In an app that speaks of no user there is no one to restrict. -->

User(.Id) is an entity type.
Access Role(.Name) is an entity type.
Function(.Name) is an entity type.
Permission is a value type.
  The possible values of Permission are 'create', 'read', 'update', 'delete'.

User has Access Role.
Access Role is authorized for Permission on Function.
Object Type has Permission.
User is authorized for Permission on Function. +
+ User is authorized for Permission on Function if that User has some Access Role and that Access Role is authorized for that Permission on that Function.
