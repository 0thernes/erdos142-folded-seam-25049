module
public import FamilyJ
public import StatementChallenge

/-! Statement-matching check, documented equivalent of Comparator.
Each `example` asks Lean to accept the proved root theorem as a proof of the
challenge statement. This succeeds only if the two types are definitionally
equal, so it checks that the proved theorem has exactly the stated statement.
`#print axioms` then lists the axioms of each proved theorem. -/

example : @StatementChallenge.familyJ = @familyJ := rfl
example : @StatementChallenge.everyLength = @everyLength := rfl
example : @StatementChallenge.eventual = @eventual := rfl

#check @familyJ
#check @everyLength
#check @eventual
#print axioms familyJ
#print axioms everyLength
#print axioms eventual
