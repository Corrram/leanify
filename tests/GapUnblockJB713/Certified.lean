import GapUnblockJB713.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB713.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB713 "article.tex" using GapUnblockJB713.Proofs
