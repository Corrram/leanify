import GapUnblockJB112.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB112.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB112 "article.tex" using GapUnblockJB112.Proofs
