"""Build a focused, offline proof reader for the generated application UI."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HOST = Path(__file__).resolve().parent
BIN = HOST / ".lake/build/bin"

THEOREMS = """
Core.app_from_facts
Core.presentedFromFacts
Core.Surface.redraw
Core.Surface.fromDesign
Core.Surface.preservesDesign
Core.Surface.transitions
Core.Surface.visible
Core.SurfacePlan.correct
Core.GridSizing.correct
Core.PaneProgram.correct
Core.PaneInteraction.correct
Core.FieldDesign.correct
Core.ScreenDelta.correct
Core.WatchPlan.correct
Core.CrudProof.correct
Core.JoinSlice.correct
Core.JoinSlice.mandatory
Core.IndexedChecks.correct
Core.Reach.correct
Core.Reach.limited_model
Core.Reach.reachV_correct
Core.Reach.verdict
Core.restored_memberships
Deadline.Uefi.Screen.counts
Deadline.Uefi.Screen.sound
""".split()

DECLARATIONS = """
Core.AutoPlacement.Correct
Core.ControlReadings.Correct
Core.CrudProof.Correct
Core.CrudProof.admissible
Core.CrudProof.enable
Core.DesignReadings.Correct
Core.DesignedByCSDP
Core.DomainMeaning.Correct
Core.Fact
Core.FieldDesign.Correct
Core.FieldDesign.design
Core.FieldDesign.validValue
Core.FieldDesign.withReturns
Core.GridArrangement.Correct
Core.GridProtocol.Correct
Core.GridSizing.Correct
Core.GridSizing.layout
Core.GridTracks.Correct
Core.KernelReadings.Correct
Core.Layout.Correct
Core.MappedByRMAP
Core.IndexedChecks.Correct
Core.IndexedChecks.indexedMandatory
Core.IndexedChecks.indexedParticipation
Core.JoinSlice.Correct
Core.JoinSlice.Matches
Core.JoinSlice.Plays
Core.JoinSlice.Witness
Core.Microkernel.Correct
Core.Obj
Core.PaneInteraction.Correct
Core.PaneProgram.Correct
Core.PaneProgram.stepF
Core.PaneProgram.verb
Core.PresentedFromFacts
Core.Reach.Closed
Core.Reach.Correct
Core.Reach.Plan
Core.Reach.Plan.ok
Core.Reach.Plan.reachV
Core.Reach.Reached
Core.Reach.Read
Core.Reach.Wants
Core.RunByAST
Core.SchemaView.Correct
Core.ScreenDelta.Correct
Core.ScreenDelta.applyEdits
Core.ScreenDelta.delta
Core.ScreenDelta.refresh
Core.ScreenDelta.revisit
Core.Serve.Frames.Bindings
Core.Serve.Frames.IndexCorrect
Core.Serve.Frames.Placement
Core.Serve.Frames.Row
Core.ServedByHATEOAS
Core.Surface.Correct
Core.Surface.Design
Core.Surface.English.Correct
Core.Surface.English.ViewCorrespondence.Correct
Core.Surface.English.Visibility.Correct
Core.Surface.FromDesign
Core.Surface.PreservesDesign
Core.Surface.Readable
Core.Surface.Redraw
Core.Surface.Request
Core.Surface.display
Core.Surface.missingBindings
Core.Surface.present
Core.Surface.shown
Core.Surface.step
Core.SurfacePlan.Correct
Core.SurfacePlan.Plan
Core.SurfacePlan.resolve
Core.SymbolicExecution
Core.TheoremReadings.Correct
Core.WatchPlan.Correct
Core.designRows
Core.navigate
Deadline.Uefi.Screen.Price
Deadline.Uefi.Screen.Sound
Deadline.Uefi.Screen.allowance
""".split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="A fresh output directory")
    out = parser.parse_args().directory.resolve()
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(BIN.parent / "lib/lean"))

    def export(tool, *args):
        exe = BIN / (tool + (".exe" if os.name == "nt" else ""))
        subprocess.run([exe, *args], env=env, cwd=HOST, check=True)

    export("proof-readings", "--archive-english", out / "written", *THEOREMS)
    export("proof-sources", out / "definitions.json", *DECLARATIONS)
    subprocess.run([sys.executable, "-B", "domain_readings.py", out / "relations.json"],
                   cwd=HOST, check=True)
    subprocess.run([sys.executable, "-B", "proof_reader.py", out, out / "index.html"],
                   cwd=HOST, check=True)


if __name__ == "__main__":
    main()

