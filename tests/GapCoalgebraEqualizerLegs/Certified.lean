import GapCoalgebraEqualizerLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoalgebraEqualizerLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoalgebraEqualizerLegs "article.tex" using GapCoalgebraEqualizerLegs.Proofs
