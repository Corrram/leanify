import GapHomotopyTransformationComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomotopyTransformationComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomotopyTransformationComponents "article.tex" using GapHomotopyTransformationComponents.Proofs
