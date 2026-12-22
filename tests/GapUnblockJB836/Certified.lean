import GapUnblockJB836.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB836.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB836 "article.tex" using GapUnblockJB836.Proofs
