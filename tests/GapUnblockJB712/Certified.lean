import GapUnblockJB712.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB712.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB712 "article.tex" using GapUnblockJB712.Proofs
