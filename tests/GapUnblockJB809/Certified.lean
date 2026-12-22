import GapUnblockJB809.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB809.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB809 "article.tex" using GapUnblockJB809.Proofs
