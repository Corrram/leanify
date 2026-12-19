import GapUnblockJB2176.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2176.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2176 "article.tex" using GapUnblockJB2176.Proofs
