import GapUnblockJB1334.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1334.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1334 "article.tex" using GapUnblockJB1334.Proofs
