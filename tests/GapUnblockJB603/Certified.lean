import GapUnblockJB603.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB603.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB603 "article.tex" using GapUnblockJB603.Proofs
