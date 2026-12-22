import GapUnblockJB591.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB591.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB591 "article.tex" using GapUnblockJB591.Proofs
