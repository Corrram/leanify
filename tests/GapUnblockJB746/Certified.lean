import GapUnblockJB746.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB746.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB746 "article.tex" using GapUnblockJB746.Proofs
