import GapUnblockJB2150.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2150.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2150 "article.tex" using GapUnblockJB2150.Proofs
