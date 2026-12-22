import GapUnblockJB779.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB779.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB779 "article.tex" using GapUnblockJB779.Proofs
