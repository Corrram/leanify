import Leanify.Meta
import Leanify.Library.Fields

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Colorings.vocabulary : Leanify.Vocab := Leanify.Fields.select ["graphs"]

#leanify_article Colorings "article.tex" "fnv1a64:5605437e8cba36b7" with Colorings.vocabulary
