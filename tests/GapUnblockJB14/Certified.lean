import GapUnblockJB14.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB14.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB14 "article.tex" using GapUnblockJB14.Proofs
