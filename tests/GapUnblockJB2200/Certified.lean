import GapUnblockJB2200.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2200.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2200 "article.tex" using GapUnblockJB2200.Proofs
