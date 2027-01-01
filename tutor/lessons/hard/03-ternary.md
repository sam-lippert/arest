# Lesson H3: A fact about three things

**Goal:** Write a fact type with three roles, and its uniqueness.
**Before:** H2

What a plan costs depends on how often you pay. No two of plan, interval and price say that, so it is one fact about three things. Its uniqueness spans all of its roles but one: for each plan and interval there is one price.

Where a smaller part were unique, such as the plan alone, the fact would be two facts in one sentence. Say them apart then.

## Do it

~~~ readings
Plan(.Plan Name) is an entity type.
Plan Name is a value type.
Interval is a value type.
  The possible values of Interval are 'month', 'year'.
Price is a value type.
Plan costs Price per Interval.
  For each Plan and Interval, that Plan costs at most one Price per that Interval.
~~~

~~~ assert
[[["PlanCostsPricePerInterval", "basic", "10", "month"], ["PlanCostsPricePerInterval", "basic", "100", "year"]]]
~~~

~~~ assert refused
[[["PlanCostsPricePerInterval", "basic", "12", "month"]]]
~~~

## Check

~~~ expect
Plan 'basic' costs what Price per Interval 'year'?
= 100
~~~

**Next:** [H4: A rule](04-rule.md)
