import GapCartanRootSpaces.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCartanRootSpaces.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCartanRootSpaces "article.tex" using GapCartanRootSpaces.Proofs
