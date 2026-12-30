import GUI.App
import GUI.Files
import GUI.Hello
import GUI.Main
import GUI.Measure
import GUI.Menus
import GUI.Pad
import GUI.Pace
import GUI.Shell
import GUI.Sound
import GUI.Spec.Frame
import GUI.Spec.Lemmas
import GUI.Spec.Requests
import GUI.Start

/-!
# The LeanNES window on lean-gtk

The umbrella of the `GUI` library: one import per module under `GUI/`. The modules are built
without it (the library is found by a glob); it is here so that one import gives all of them.
-/
