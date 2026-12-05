import EMLR10.Core

open IndependentDuodenary
open EMLR10.Core

def exampleFrame : Frame := ⟨"r0"⟩
def exampleProgram : Program :=
  ⟨exampleFrame, .compose (.add 6) (.mul 2)⟩

example : wellFormed exampleProgram := by
  apply WF.compose <;> constructor

example : run exampleProgram 3 = 12 := by decide

/- The twelve-state reference uses the existing shift-by-six antipode and
reflection operations.  Starting at 7, antipode then reflection yields 11. -/
def reflAfterAntipode : StationExpr := .compose .reflect (.shift 6)

example : stationMeaning reflAfterAntipode 7 = 11 := by decide
example : antipode (7 : ZMod 12) = 1 := by decide

#eval (run exampleProgram 3).val
#eval (stationMeaning reflAfterAntipode (7 : ZMod 12)).val
