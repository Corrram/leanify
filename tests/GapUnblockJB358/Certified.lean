import GapUnblockJB358.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB358.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB358 "article.tex" using GapUnblockJB358.Proofs
