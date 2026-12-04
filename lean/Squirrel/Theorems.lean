import Squirrel.Main

/-!
# The theorems

Their statements are the definitions of `SquirrelStatement.lean`. No computation is used.
-/
namespace Squirrel

/-- **A trap needs an earlier outer-before-inner event, at the square 2 rings straight out of the
trap square, that was not repaired.** -/
theorem trap_needs_unrepaired_event : TrapNeedsUnrepairedEvent := trap_needs_unrepaired_event'

/-- **If the repair conjecture holds, the walk never ends.** -/
theorem repair_gives_never_trapped : RepairGivesNeverTrapped := repair_gives_never_trapped'

/-- **If the repair conjecture holds, no square is ever cut off.** -/
theorem repair_gives_no_square_cut_off : RepairGivesNoSquareCutOff :=
  repair_gives_no_square_cut_off'

end Squirrel
