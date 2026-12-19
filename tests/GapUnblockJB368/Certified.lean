import GapUnblockJB368.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB368.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB368 "article.tex" using GapUnblockJB368.Proofs
