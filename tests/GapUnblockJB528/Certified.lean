import GapUnblockJB528.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB528.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB528 "article.tex" using GapUnblockJB528.Proofs
