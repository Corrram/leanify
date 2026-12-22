import GapUnblockJB841.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB841.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB841 "article.tex" using GapUnblockJB841.Proofs
