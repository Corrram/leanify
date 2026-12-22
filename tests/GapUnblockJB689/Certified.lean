import GapUnblockJB689.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB689.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB689 "article.tex" using GapUnblockJB689.Proofs
