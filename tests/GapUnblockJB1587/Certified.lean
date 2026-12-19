import GapUnblockJB1587.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1587.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1587 "article.tex" using GapUnblockJB1587.Proofs
