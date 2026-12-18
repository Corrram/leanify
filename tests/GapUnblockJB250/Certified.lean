import GapUnblockJB250.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB250.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB250 "article.tex" using GapUnblockJB250.Proofs
