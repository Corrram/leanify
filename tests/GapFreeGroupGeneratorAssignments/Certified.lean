import GapFreeGroupGeneratorAssignments.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeGroupGeneratorAssignments.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeGroupGeneratorAssignments "article.tex" using GapFreeGroupGeneratorAssignments.Proofs
