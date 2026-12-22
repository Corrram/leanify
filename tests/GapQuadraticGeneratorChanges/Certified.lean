import GapQuadraticGeneratorChanges.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuadraticGeneratorChanges.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuadraticGeneratorChanges "article.tex" using GapQuadraticGeneratorChanges.Proofs
