import GapUnblockJB925.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB925.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB925 "article.tex" using GapUnblockJB925.Proofs
