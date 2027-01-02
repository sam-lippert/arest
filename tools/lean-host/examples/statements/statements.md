# A shop that is asked by mail

Plan(.Name) is an entity type.
Feature(.Name) is an entity type.
Region(.Name) is an entity type.
Customer(.Name) is an entity type.
Message(.Number) is an entity type.
Reply(.Number) is an entity type.

Monthly Price is a value type.
  The data type of Monthly Price is decimal.

Plan costs Monthly Price / Monthly Price is the cost of Plan.
  Each Plan costs at most one Monthly Price.
Plan includes Feature.
  Each Plan, Feature combination occurs at most once in the population of Plan includes Feature.
Plan is open to newcomers.
Plan is sold in Region at Monthly Price.
  For each Plan and Region, that Plan is sold in that Region at at most one Monthly Price.
Customer is on Plan.
  Each Customer is on at most one Plan.

Plan 'Starter' costs Monthly Price 19.
Plan 'Growth' costs Monthly Price 79.
Plan 'Growth' includes Feature 'Exports'.
Plan 'Growth' includes Feature 'Alerts'.
Plan 'Starter' is open to newcomers.
Plan 'Starter' is sold in Region 'North' at Monthly Price 21.
Customer 'Ada' is on Plan 'Starter'.

## What may be stated

Fact Type 'Plan costs Monthly Price' may be stated.
Fact Type 'Plan includes Feature' may be stated.
Fact Type 'Plan is open to newcomers' may be stated.
Fact Type 'Plan is sold in Region at Monthly Price' may be stated.
Fact Type 'Customer is on Plan' may be stated.

## Messages and replies

Message claims Proposition.
  Each Message, Proposition combination occurs at most once in the population of Message claims Proposition.
Message asks Proposition.
  Each Message, Proposition combination occurs at most once in the population of Message asks Proposition.
Reply responds to Message.
  Each Reply responds to exactly one Message.
Reply states Proposition.
  Each Reply, Proposition combination occurs at most once in the population of Reply states Proposition.

Reply answers Proposition. *
* Reply answers Proposition1 iff that Reply responds to some Message and that Message asks that Proposition1 and that Proposition1 is identified by some Statement1 and that Reply states some Proposition2 and that Proposition2 is identified by some Statement2 and that Statement2 answers that Statement1.
Reply passes over Proposition. *
* Reply passes over Proposition iff that Reply responds to some Message and that Message asks that Proposition and that Proposition is answered and it is not true that that Reply answers that Proposition.
Message waits for a person. *
* Message waits for a person iff that Message asks some Proposition and it is not true that that Proposition is answered.

It is forbidden that some Reply states some Proposition that is contradicted.
It is forbidden that some Reply states some Proposition that is outside the readings.
It is forbidden that some Reply passes over some Proposition.
